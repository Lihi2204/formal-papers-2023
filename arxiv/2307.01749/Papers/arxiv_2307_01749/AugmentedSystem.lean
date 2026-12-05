module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Beck, David Lannes, Lisl Weynans,
   "A numerical method for wave-structure interactions in the Boussinesq regime",
   arXiv:2307.01749, https://arxiv.org/abs/2307.01749. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2307_01749.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Augmented ODE System, Block-Triangular Reduction, Forced Motion, and Symmetric Case

Algebraic formulation of the coupled ODE system (Section 2.3) and explicit expressions of the
augmented 7-dimensional vector field `G`, its 5-dimensional fixed/forced reduction with the
exact control-force law, and its 4-dimensional symmetric reduction (Appendix A.2-A.4) of
Beck, Lannes, and Weynans (`arXiv:2307.01749`).

## Main declarations

- `couplingMatrix`, `elimMatrix`, `couplingMatrixTilde`, `couplingDetD`, `couplingMatrixTildeInv`:
  coupling matrix `M`, block-elimination matrix `E`, block-triangular matrix `M̃ = E M`,
  determinant factor `D`, and explicit inverse `M̃⁻¹`.
- `elimMatrix_mul_couplingMatrix`, `couplingDetD_neg`, `couplingMatrixTilde_mul_inv`,
  `couplingMatrixTildeInv_mul`, `couplingMatrix_isUnit`: block-triangularization and
  invertibility under physical positivity assumptions.
- `quadVec`, `quadVecTilde`, `linearVec`, `linearVecTilde`, `forcingVec`, `forcingVecTilde`:
  nonlinear quadratic, linear, and forcing vectors before and after elimination.
- `elimMatrix_transforms_system`, `original_system_iff_coupling_ode`,
  `original_system_implies_coupling_ode`: exact equivalence between eqs. (2.3)-(2.4), (2.8),
  the coupled system (2.11), and the eliminated system (A.2).
- `augmentedVectorFieldI`, `augmentedVectorField`, `sourceTermPlus`, `sourceTermMinus`,
  `augmentedVectorField_iff_coupling_ode`, `augmentedVectorField_trace_row_plus`,
  `augmentedVectorField_trace_row_minus`: 7-dimensional augmented ODE `G` and recovery of
  the trace ODEs of Proposition 2.1.
- `forcedMatrixTilde`, `forcedMatrixTildeInv`, `forcedVectorField`, `forcedControlForce`,
  `forced_control_force_iff`: Appendix A.3 reduction and Remark `remcontrol` control law.
- `symMatrix`, `symMatrixInv`, `symVectorField`, `augmented_reduces_to_symmetric`:
  Appendix A.4 symmetric reduction.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_01749

/-! ### Matrices of Section 2.3 and Appendix A.2 -/

/-- Coupling matrix `M` of the second-order ODE system (eq. `defMtot`, `defMtotapp`). -/
def couplingMatrix (ℓ κ α τSq hP hM : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![α, 0, κ ^ 2 / (2 * ℓ) * (1 / hP), -(κ ^ 2 / (2 * ℓ)) * (1 / hM)],
    ![0, τSq, -(1 / 2) * (κ ^ 2 / hP), -(1 / 2) * (κ ^ 2 / hM)],
    ![-κ, ℓ * κ, κ ^ 2, 0],
    ![κ, ℓ * κ, 0, κ ^ 2]]

/-- Upper-triangular elimination matrix `E` transforming `M` into block-triangular form
(Appendix A.2). -/
def elimMatrix (ℓ hP hM : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, -(1 / (2 * ℓ)) * (1 / hP), (1 / (2 * ℓ)) * (1 / hM)],
    ![0, 1, (1 / 2) * (1 / hP), (1 / 2) * (1 / hM)],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

/-- Inverse of the elimination matrix `E`. -/
def elimMatrixInv (ℓ hP hM : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, (1 / (2 * ℓ)) * (1 / hP), -(1 / (2 * ℓ)) * (1 / hM)],
    ![0, 1, -(1 / 2) * (1 / hP), -(1 / 2) * (1 / hM)],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

/-- Block-triangular coupling matrix `M̃ = E M` (eq. `defMtotapp2`). -/
def couplingMatrixTilde (ℓ κ α τSq hP hM : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![α + κ / ℓ * avgPair (1 / hP) (1 / hM), -(κ / 2) * jumpPair (1 / hP) (1 / hM), 0, 0],
    ![-(κ / 2) * jumpPair (1 / hP) (1 / hM), τSq + κ * ℓ * avgPair (1 / hP) (1 / hM), 0, 0],
    ![-κ, ℓ * κ, κ ^ 2, 0],
    ![κ, ℓ * κ, 0, κ ^ 2]]

/-- Determinant denominator `D` of the top-left `2 × 2` block of `M̃` (eq. `defDapp`). -/
def couplingDetD (ℓ κ α τSq hP hM : ℝ) : ℝ :=
  -4 * (α + κ / ℓ * avgPair (1 / hP) (1 / hM)) * (τSq + κ * ℓ * avgPair (1 / hP) (1 / hM)) +
    κ ^ 2 * jumpPair (1 / hP) (1 / hM) ^ 2

/-- Explicit inverse `M̃⁻¹` of the block-triangular coupling matrix (eq. `invMexpl`). -/
def couplingMatrixTildeInv (ℓ κ α τSq hP hM : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let D := couplingDetD ℓ κ α τSq hP hM
  ![![-(4 / D) * (τSq + κ * ℓ * avgPair (1 / hP) (1 / hM)),
      -(2 * κ / D) * jumpPair (1 / hP) (1 / hM), 0, 0],
    ![-(2 * κ / D) * jumpPair (1 / hP) (1 / hM),
      -(4 / D) * (α + κ / ℓ * avgPair (1 / hP) (1 / hM)), 0, 0],
    ![-(4 / (κ * D)) * (τSq + κ * ℓ * (1 / hM)),
      (4 / (κ * D)) * (κ * (1 / hM) + ℓ * α), 1 / κ ^ 2, 0],
    ![(4 / (κ * D)) * (τSq + κ * ℓ * (1 / hP)),
      (4 / (κ * D)) * (κ * (1 / hP) + ℓ * α), 0, 1 / κ ^ 2]]

theorem couplingMatrix_def (ℓ κ α τSq hP hM : ℝ) :
    couplingMatrix ℓ κ α τSq hP hM =
      ![![α, 0, κ ^ 2 / (2 * ℓ) * (1 / hP), -(κ ^ 2 / (2 * ℓ)) * (1 / hM)],
        ![0, τSq, -(1 / 2) * (κ ^ 2 / hP), -(1 / 2) * (κ ^ 2 / hM)],
        ![-κ, ℓ * κ, κ ^ 2, 0], ![κ, ℓ * κ, 0, κ ^ 2]] := by rfl

theorem elimMatrix_def (ℓ hP hM : ℝ) :
    elimMatrix ℓ hP hM =
      ![![1, 0, -(1 / (2 * ℓ)) * (1 / hP), (1 / (2 * ℓ)) * (1 / hM)],
        ![0, 1, (1 / 2) * (1 / hP), (1 / 2) * (1 / hM)],
        ![0, 0, 1, 0], ![0, 0, 0, 1]] := by rfl

theorem elimMatrixInv_def (ℓ hP hM : ℝ) :
    elimMatrixInv ℓ hP hM =
      ![![1, 0, (1 / (2 * ℓ)) * (1 / hP), -(1 / (2 * ℓ)) * (1 / hM)],
        ![0, 1, -(1 / 2) * (1 / hP), -(1 / 2) * (1 / hM)],
        ![0, 0, 1, 0], ![0, 0, 0, 1]] := by rfl

theorem couplingMatrixTilde_def (ℓ κ α τSq hP hM : ℝ) :
    couplingMatrixTilde ℓ κ α τSq hP hM =
      ![![α + κ / ℓ * avgPair (1 / hP) (1 / hM), -(κ / 2) * jumpPair (1 / hP) (1 / hM), 0, 0],
        ![-(κ / 2) * jumpPair (1 / hP) (1 / hM), τSq + κ * ℓ * avgPair (1 / hP) (1 / hM), 0, 0],
        ![-κ, ℓ * κ, κ ^ 2, 0], ![κ, ℓ * κ, 0, κ ^ 2]] := by rfl

theorem couplingDetD_def (ℓ κ α τSq hP hM : ℝ) :
    couplingDetD ℓ κ α τSq hP hM =
      -4 * (α + κ / ℓ * avgPair (1 / hP) (1 / hM)) * (τSq + κ * ℓ * avgPair (1 / hP) (1 / hM)) +
        κ ^ 2 * jumpPair (1 / hP) (1 / hM) ^ 2 := by rfl

theorem couplingMatrixTildeInv_def (ℓ κ α τSq hP hM : ℝ) :
    couplingMatrixTildeInv ℓ κ α τSq hP hM =
      let D := couplingDetD ℓ κ α τSq hP hM
      ![![-(4 / D) * (τSq + κ * ℓ * avgPair (1 / hP) (1 / hM)),
          -(2 * κ / D) * jumpPair (1 / hP) (1 / hM), 0, 0],
        ![-(2 * κ / D) * jumpPair (1 / hP) (1 / hM),
          -(4 / D) * (α + κ / ℓ * avgPair (1 / hP) (1 / hM)), 0, 0],
        ![-(4 / (κ * D)) * (τSq + κ * ℓ * (1 / hM)),
          (4 / (κ * D)) * (κ * (1 / hM) + ℓ * α), 1 / κ ^ 2, 0],
        ![(4 / (κ * D)) * (τSq + κ * ℓ * (1 / hP)),
          (4 / (κ * D)) * (κ * (1 / hP) + ℓ * α), 0, 1 / κ ^ 2]] := by rfl

theorem elimMatrix_mul_inv (ℓ hP hM : ℝ) :
    elimMatrix ℓ hP hM * elimMatrixInv ℓ hP hM = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, elimMatrix_def, elimMatrixInv_def]
  fin_cases i <;> fin_cases j <;> simp

theorem elimMatrixInv_mul (ℓ hP hM : ℝ) :
    elimMatrixInv ℓ hP hM * elimMatrix ℓ hP hM = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, elimMatrix_def, elimMatrixInv_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Multiplying `M` on the left by `E` produces the block-triangular matrix `M̃`
(Appendix A.2, eq. `defMtotapp2`). -/
theorem elimMatrix_mul_couplingMatrix {ℓ : ℝ} (hℓ : ℓ ≠ 0) (κ α τSq hP hM : ℝ) :
    elimMatrix ℓ hP hM * couplingMatrix ℓ κ α τSq hP hM =
      couplingMatrixTilde ℓ κ α τSq hP hM := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, elimMatrix_def, couplingMatrix_def,
    couplingMatrixTilde_def]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hℓ] <;> ring

/-- Under physical positivity conditions, the determinant factor `D` is strictly negative. -/
theorem couplingDetD_neg {ℓ κ α τSq hP hM : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τSq) (hhP : 0 < hP) (hhM : 0 < hM) :
    couplingDetD ℓ κ α τSq hP hM < 0 := by
  rw [couplingDetD_def, avgPair_apply, jumpPair_apply]
  have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
  have hdiff :
      4 * ((1 / hP + 1 / hM) / 2) ^ 2 - (1 / hP - 1 / hM) ^ 2 = 4 / (hP * hM) := by
    have hhPne : hP ≠ 0 := ne_of_gt hhP
    have hhMne : hM ≠ 0 := ne_of_gt hhM
    field_simp [hhPne, hhMne]
    ring
  have hterm :
      -4 * (α + κ / ℓ * ((1 / hP + 1 / hM) / 2)) * (τSq + κ * ℓ * ((1 / hP + 1 / hM) / 2)) +
          κ ^ 2 * (1 / hP - 1 / hM) ^ 2 =
        -4 * α * τSq - 4 * α * κ * ℓ * ((1 / hP + 1 / hM) / 2) -
          4 * (κ / ℓ) * τSq * ((1 / hP + 1 / hM) / 2) -
          κ ^ 2 * (4 * ((1 / hP + 1 / hM) / 2) ^ 2 - (1 / hP - 1 / hM) ^ 2) := by
    field_simp [hℓne]
    ring
  rw [hterm, hdiff]
  have h1 : 0 < 4 * α * τSq := by positivity
  have h2 : 0 < 4 * α * κ * ℓ * ((1 / hP + 1 / hM) / 2) := by positivity
  have h3 : 0 < 4 * (κ / ℓ) * τSq * ((1 / hP + 1 / hM) / 2) := by positivity
  have h4 : 0 < κ ^ 2 * (4 / (hP * hM)) := by positivity
  linarith

/-- Right-inverse verification `M̃ * M̃⁻¹ = I` (eq. `invMexpl`). -/
theorem couplingMatrixTilde_mul_inv {ℓ κ α τSq hP hM : ℝ}
    (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hD : couplingDetD ℓ κ α τSq hP hM ≠ 0) :
    couplingMatrixTilde ℓ κ α τSq hP hM * couplingMatrixTildeInv ℓ κ α τSq hP hM = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, couplingMatrixTilde_def, couplingMatrixTildeInv_def]
  set D := couplingDetD ℓ κ α τSq hP hM
  have hD_eq : D = -4 * (α + κ / ℓ * ((1 / hP + 1 / hM) / 2)) *
      (τSq + κ * ℓ * ((1 / hP + 1 / hM) / 2)) + κ ^ 2 * (1 / hP - 1 / hM) ^ 2 := by
    dsimp only [D]; rw [couplingDetD_def, avgPair_apply, jumpPair_apply]
  fin_cases i <;> fin_cases j <;> simp
  all_goals field_simp [hℓ, hκ, hD]
  all_goals rw [hD_eq]; field_simp [hℓ]
  all_goals ring

/-- Left-inverse verification `M̃⁻¹ * M̃ = I` (eq. `invMexpl`). -/
theorem couplingMatrixTildeInv_mul {ℓ κ α τSq hP hM : ℝ}
    (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hD : couplingDetD ℓ κ α τSq hP hM ≠ 0) :
    couplingMatrixTildeInv ℓ κ α τSq hP hM * couplingMatrixTilde ℓ κ α τSq hP hM = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, couplingMatrixTilde_def, couplingMatrixTildeInv_def]
  set D := couplingDetD ℓ κ α τSq hP hM
  have hD_eq : D = -4 * (α + κ / ℓ * ((1 / hP + 1 / hM) / 2)) *
      (τSq + κ * ℓ * ((1 / hP + 1 / hM) / 2)) + κ ^ 2 * (1 / hP - 1 / hM) ^ 2 := by
    dsimp only [D]; rw [couplingDetD_def, avgPair_apply, jumpPair_apply]
  fin_cases i <;> fin_cases j <;> simp
  all_goals field_simp [hℓ, hκ, hD]
  all_goals rw [hD_eq]; field_simp [hℓ]
  all_goals ring

/-- Invertibility of the coupling matrix `M` under physical positivity assumptions
(Section 2.3, eq. `defMtot`). -/
theorem couplingMatrix_isUnit {ℓ κ α τSq hP hM : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hα : 0 < α) (hτ : 0 < τSq) (hhP : 0 < hP) (hhM : 0 < hM) :
    IsUnit (couplingMatrix ℓ κ α τSq hP hM).det := by
  have hD : couplingDetD ℓ κ α τSq hP hM ≠ 0 :=
    ne_of_lt (couplingDetD_neg hℓ hκ hα hτ hhP hhM)
  have hmul :
      couplingMatrix ℓ κ α τSq hP hM *
        (couplingMatrixTildeInv ℓ κ α τSq hP hM * elimMatrix ℓ hP hM) = 1 := by
    have hL :
        (couplingMatrixTildeInv ℓ κ α τSq hP hM * elimMatrix ℓ hP hM) *
          couplingMatrix ℓ κ α τSq hP hM = 1 := by
      rw [Matrix.mul_assoc, elimMatrix_mul_couplingMatrix (ne_of_gt hℓ),
        couplingMatrixTildeInv_mul (ne_of_gt hℓ) (ne_of_gt hκ) hD]
    exact mul_eq_one_comm.mp hL
  have hdet :
      (couplingMatrix ℓ κ α τSq hP hM).det *
        (couplingMatrixTildeInv ℓ κ α τSq hP hM * elimMatrix ℓ hP hM).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

/-! ### Quadratic, Linear, and Forcing Vectors (Appendix A.2) -/

/-- Nonlinear quadratic vector `Q = (Q_i, Q_δ, Q_+, Q_-)^T` in the coupled ODE system (2.11)
with the sign of `Q_±` matching eq. (2.8) and the eliminated vector `Q̃` (Appendix A.2). -/
def quadVec (ℓ α' β hP hM qi δ' ζP ζM : ℝ) : Fin 4 → ℝ :=
  ![-α' * qi * δ' - (1 / (4 * ℓ)) * (((-ℓ * δ' + qi) / hP) ^ 2 - ((ℓ * δ' + qi) / hM) ^ 2),
    β * δ' ^ 2 + (1 / 2) * α' * qi ^ 2 +
      (1 / 4) * (((-ℓ * δ' + qi) / hP) ^ 2 + ((ℓ * δ' + qi) / hM) ^ 2),
    -(1 / 2) * ζP ^ 2 - (1 / hP) * (-ℓ * δ' + qi) ^ 2,
    -(1 / 2) * ζM ^ 2 - (1 / hM) * (ℓ * δ' + qi) ^ 2]

/-- Eliminated nonlinear quadratic vector `Q̃ = (Q̃_i, Q̃_δ, Q̃_+, Q̃_-)^T` (Appendix A.2). -/
def quadVecTilde (ℓ α' β hP hM qi δ' ζP ζM : ℝ) : Fin 4 → ℝ :=
  ![-(1 / (4 * ℓ)) * jumpPair (ζP ^ 2 / hP) (ζM ^ 2 / hM) +
      (1 / 4) * ℓ * jumpPair (1 / hP ^ 2) (1 / hM ^ 2) * δ' ^ 2 +
      (1 / (4 * ℓ)) * jumpPair (1 / hP ^ 2) (1 / hM ^ 2) * qi ^ 2 -
      (α' + avgPair (1 / hP ^ 2) (1 / hM ^ 2)) * δ' * qi,
    (1 / 2) * avgPair (ζP ^ 2 / hP) (ζM ^ 2 / hM) +
      (β - (1 / 2) * ℓ ^ 2 * avgPair (1 / hP ^ 2) (1 / hM ^ 2)) * δ' ^ 2 +
      (1 / 2) * (α' - avgPair (1 / hP ^ 2) (1 / hM ^ 2)) * qi ^ 2 +
      (1 / 2) * ℓ * jumpPair (1 / hP ^ 2) (1 / hM ^ 2) * δ' * qi,
    -(1 / 2) * ζP ^ 2 - (1 / hP) * qi ^ 2 - ℓ ^ 2 * (1 / hP) * δ' ^ 2 +
      2 * ℓ * (1 / hP) * qi * δ',
    -(1 / 2) * ζM ^ 2 - (1 / hM) * qi ^ 2 - ℓ ^ 2 * (1 / hM) * δ' ^ 2 -
      2 * ℓ * (1 / hM) * qi * δ']

/-- Linear restoring vector `(⟦ζ⟧ / (2 ℓ), δ - ⟨ζ⟩, ζ_+, ζ_-)^T` in eq. (2.11). -/
def linearVec (ℓ δ ζP ζM : ℝ) : Fin 4 → ℝ :=
  ![jumpPair ζP ζM / (2 * ℓ), δ - avgPair ζP ζM, ζP, ζM]

/-- Eliminated linear restoring vector `(0, δ, ζ_+, ζ_-)^T` in eq. (A.2). -/
def linearVecTilde (δ ζP ζM : ℝ) : Fin 4 → ℝ :=
  ![0, δ, ζP, ζM]

/-- Forcing vector `(0, F_ext, R_+, R_-)^T` in eq. (2.11). -/
def forcingVec (F_ext R_P R_M : ℝ) : Fin 4 → ℝ :=
  ![0, F_ext, R_P, R_M]

/-- Eliminated forcing vector in eq. (A.2). -/
def forcingVecTilde (ℓ hP hM F_ext R_P R_M : ℝ) : Fin 4 → ℝ :=
  ![-(jumpPair (R_P / hP) (R_M / hM)) / (2 * ℓ),
    avgPair (R_P / hP) (R_M / hM) + F_ext, R_P, R_M]

theorem quadVec_def (ℓ α' β hP hM qi δ' ζP ζM : ℝ) :
    quadVec ℓ α' β hP hM qi δ' ζP ζM =
      ![-α' * qi * δ' - (1 / (4 * ℓ)) * (((-ℓ * δ' + qi) / hP) ^ 2 - ((ℓ * δ' + qi) / hM) ^ 2),
        β * δ' ^ 2 + (1 / 2) * α' * qi ^ 2 +
          (1 / 4) * (((-ℓ * δ' + qi) / hP) ^ 2 + ((ℓ * δ' + qi) / hM) ^ 2),
        -(1 / 2) * ζP ^ 2 - (1 / hP) * (-ℓ * δ' + qi) ^ 2,
        -(1 / 2) * ζM ^ 2 - (1 / hM) * (ℓ * δ' + qi) ^ 2] := by rfl

theorem quadVecTilde_def (ℓ α' β hP hM qi δ' ζP ζM : ℝ) :
    quadVecTilde ℓ α' β hP hM qi δ' ζP ζM =
      ![-(1 / (4 * ℓ)) * jumpPair (ζP ^ 2 / hP) (ζM ^ 2 / hM) +
          (1 / 4) * ℓ * jumpPair (1 / hP ^ 2) (1 / hM ^ 2) * δ' ^ 2 +
          (1 / (4 * ℓ)) * jumpPair (1 / hP ^ 2) (1 / hM ^ 2) * qi ^ 2 -
          (α' + avgPair (1 / hP ^ 2) (1 / hM ^ 2)) * δ' * qi,
        (1 / 2) * avgPair (ζP ^ 2 / hP) (ζM ^ 2 / hM) +
          (β - (1 / 2) * ℓ ^ 2 * avgPair (1 / hP ^ 2) (1 / hM ^ 2)) * δ' ^ 2 +
          (1 / 2) * (α' - avgPair (1 / hP ^ 2) (1 / hM ^ 2)) * qi ^ 2 +
          (1 / 2) * ℓ * jumpPair (1 / hP ^ 2) (1 / hM ^ 2) * δ' * qi,
        -(1 / 2) * ζP ^ 2 - (1 / hP) * qi ^ 2 - ℓ ^ 2 * (1 / hP) * δ' ^ 2 +
          2 * ℓ * (1 / hP) * qi * δ',
        -(1 / 2) * ζM ^ 2 - (1 / hM) * qi ^ 2 - ℓ ^ 2 * (1 / hM) * δ' ^ 2 -
          2 * ℓ * (1 / hM) * qi * δ'] := by rfl

theorem linearVec_def (ℓ δ ζP ζM : ℝ) :
    linearVec ℓ δ ζP ζM = ![jumpPair ζP ζM / (2 * ℓ), δ - avgPair ζP ζM, ζP, ζM] := by rfl

theorem linearVecTilde_def (δ ζP ζM : ℝ) :
    linearVecTilde δ ζP ζM = ![0, δ, ζP, ζM] := by rfl

theorem forcingVec_def (F_ext R_P R_M : ℝ) :
    forcingVec F_ext R_P R_M = ![0, F_ext, R_P, R_M] := by rfl

theorem forcingVecTilde_def (ℓ hP hM F_ext R_P R_M : ℝ) :
    forcingVecTilde ℓ hP hM F_ext R_P R_M =
      ![-(jumpPair (R_P / hP) (R_M / hM)) / (2 * ℓ),
        avgPair (R_P / hP) (R_M / hM) + F_ext, R_P, R_M] := by rfl

/-- Multiplying the right-hand side of the coupled ODE (2.11) by the elimination matrix `E`
yields the eliminated right-hand side of eq. (A.2) whenever `h_± = 1 + ε ζ_± ≠ 0`. -/
theorem elimMatrix_transforms_system
    {ℓ ε α' β δ qi δ' ζP ζM F_ext R_P R_M : ℝ}
    (hℓ : ℓ ≠ 0) (hhP : waterDepth ε ζP ≠ 0) (hhM : waterDepth ε ζM ≠ 0) :
    let hP := waterDepth ε ζP
    let hM := waterDepth ε ζM
    (elimMatrix ℓ hP hM).mulVec
        (-linearVec ℓ δ ζP ζM + ε • quadVec ℓ α' β hP hM qi δ' ζP ζM + forcingVec F_ext R_P R_M) =
      -linearVecTilde δ ζP ζM + ε • quadVecTilde ℓ α' β hP hM qi δ' ζP ζM +
        forcingVecTilde ℓ hP hM F_ext R_P R_M := by
  dsimp only
  generalize hP_eq : waterDepth ε ζP = hP at hhP ⊢
  generalize hM_eq : waterDepth ε ζM = hM at hhM ⊢
  have hP_val : hP = 1 + ε * ζP := hP_eq.symm.trans (waterDepth_apply ε ζP)
  have hM_val : hM = 1 + ε * ζM := hM_eq.symm.trans (waterDepth_apply ε ζM)
  have hrow : ∀ (a b : Fin 4 → ℝ), a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a 3 = b 3 → a = b := by
    intro a b h0 h1 h2 h3; ext i; fin_cases i <;> assumption
  apply hrow
  all_goals
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, elimMatrix_def, linearVec_def, quadVec_def, forcingVec_def,
      linearVecTilde_def, quadVecTilde_def, forcingVecTilde_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, avgPair_apply, jumpPair_apply]
    field_simp [hℓ, hhP, hhM]
    rw [hP_val, hM_val]
    ring

/-- Algebraic equivalence between the four scalar ODEs of Section 2.1-2.2 — equations
(2.3)-(2.4) with contact-point `G_±` and the two trace ODEs (2.8) with `f = ⟨q_i⟩`,
`g = -ℓ δ'` — and the matrix coupled ODE system (2.11) of Section 2.3. -/
theorem original_system_iff_coupling_ode
    {ℓ κ ε α α' β τSq δ qi δ' ζP ζM qi' δ'' ζP'' ζM'' F_ext R_P R_M : ℝ}
    (hκ : κ ≠ 0) :
    let hP := waterDepth ε ζP
    let hM := waterDepth ε ζM
    let GP := ε * (1 / 2) * ((-ℓ * δ' + qi) / hP) ^ 2 + κ ^ 2 * (1 / hP) * ζP''
    let GM := ε * (1 / 2) * ((ℓ * δ' + qi) / hM) ^ 2 + κ ^ 2 * (1 / hM) * ζM''
    (α * qi' + ε * α' * δ' * qi = -(1 / (2 * ℓ)) * jumpPair (ζP + GP) (ζM + GM) ∧
      τSq * δ'' + δ - ε * β * δ' ^ 2 - ε * (1 / 2) * α' * qi ^ 2 =
        avgPair (ζP + GP) (ζM + GM) + F_ext ∧
      ζP'' + (1 / κ ^ 2) * ζP + (ε / κ ^ 2) * ((1 / 2) * ζP ^ 2 + (qi - ℓ * δ') ^ 2 / hP) =
        (1 / κ ^ 2) * R_P + (1 / κ) * (qi' - ℓ * δ'') ∧
      ζM'' + (1 / κ ^ 2) * ζM + (ε / κ ^ 2) * ((1 / 2) * ζM ^ 2 + (qi + ℓ * δ') ^ 2 / hM) =
        (1 / κ ^ 2) * R_M - (1 / κ) * (qi' + ℓ * δ'')) ↔
    (couplingMatrix ℓ κ α τSq hP hM).mulVec ![qi', δ'', ζP'', ζM''] + linearVec ℓ δ ζP ζM =
      ε • quadVec ℓ α' β hP hM qi δ' ζP ζM + forcingVec F_ext R_P R_M := by
  intro hP hM GP GM
  have hrow :
      ∀ (a b : Fin 4 → ℝ), a = b ↔ a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 := by
    intro a b
    refine ⟨fun h => ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2, congr_fun h 3⟩, ?_⟩
    rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> assumption
  rw [hrow]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, couplingMatrix_def, linearVec_def, quadVec_def, forcingVec_def,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one, Fin.isValue, Matrix.cons_val, jumpPair_apply, avgPair_apply]
  have h1_iff :
      (α * qi' + ε * α' * δ' * qi = -(1 / (2 * ℓ)) * (ζP + GP - (ζM + GM))) ↔
        (α * qi' + 0 * δ'' + κ ^ 2 / (2 * ℓ) * (1 / hP) * ζP'' +
            -(κ ^ 2 / (2 * ℓ)) * (1 / hM) * ζM'' + (ζP - ζM) / (2 * ℓ) =
          ε * (-α' * qi * δ' - 1 / (4 * ℓ) * (((-ℓ * δ' + qi) / hP) ^ 2 -
            ((ℓ * δ' + qi) / hM) ^ 2)) + 0) := by
    dsimp only [GP, GM]; constructor <;> intro h <;> linear_combination h
  have h2_iff :
      (τSq * δ'' + δ - ε * β * δ' ^ 2 - ε * (1 / 2) * α' * qi ^ 2 =
          (ζP + GP + (ζM + GM)) / 2 + F_ext) ↔
        (0 * qi' + τSq * δ'' + -(1 / 2) * (κ ^ 2 / hP) * ζP'' +
            -(1 / 2) * (κ ^ 2 / hM) * ζM'' + (δ - (ζP + ζM) / 2) =
          ε * (β * δ' ^ 2 + 1 / 2 * α' * qi ^ 2 + 1 / 4 * (((-ℓ * δ' + qi) / hP) ^ 2 +
            ((ℓ * δ' + qi) / hM) ^ 2)) + F_ext) := by
    dsimp only [GP, GM]; constructor <;> intro h <;> linear_combination h
  have h3_iff :
      ζP'' + 1 / κ ^ 2 * ζP + ε / κ ^ 2 * (1 / 2 * ζP ^ 2 + (qi - ℓ * δ') ^ 2 / hP) =
          1 / κ ^ 2 * R_P + 1 / κ * (qi' - ℓ * δ'') ↔
        -κ * qi' + ℓ * κ * δ'' + κ ^ 2 * ζP'' + 0 * ζM'' + ζP =
          ε * (-(1 / 2) * ζP ^ 2 - 1 / hP * (-ℓ * δ' + qi) ^ 2) + R_P := by
    have hL : κ ^ 2 * (ζP'' + 1 / κ ^ 2 * ζP +
        ε / κ ^ 2 * (1 / 2 * ζP ^ 2 + (qi - ℓ * δ') ^ 2 / hP)) =
        κ ^ 2 * ζP'' + ζP + ε * (1 / 2 * ζP ^ 2 + (qi - ℓ * δ') ^ 2 / hP) := by
      field_simp [hκ]
    have hR : κ ^ 2 * (1 / κ ^ 2 * R_P + 1 / κ * (qi' - ℓ * δ'')) =
        R_P + κ * (qi' - ℓ * δ'') := by field_simp [hκ]
    constructor
    · intro h3; have h3' := congr_arg (fun x => κ ^ 2 * x) h3; linear_combination h3' - hL + hR
    · intro h3; apply mul_left_cancel₀ (pow_ne_zero 2 hκ); linear_combination hL - hR + h3
  have h4_iff :
      ζM'' + 1 / κ ^ 2 * ζM + ε / κ ^ 2 * (1 / 2 * ζM ^ 2 + (qi + ℓ * δ') ^ 2 / hM) =
          1 / κ ^ 2 * R_M - 1 / κ * (qi' + ℓ * δ'') ↔
        κ * qi' + ℓ * κ * δ'' + 0 * ζP'' + κ ^ 2 * ζM'' + ζM =
          ε * (-(1 / 2) * ζM ^ 2 - 1 / hM * (ℓ * δ' + qi) ^ 2) + R_M := by
    have hL : κ ^ 2 * (ζM'' + 1 / κ ^ 2 * ζM +
        ε / κ ^ 2 * (1 / 2 * ζM ^ 2 + (qi + ℓ * δ') ^ 2 / hM)) =
        κ ^ 2 * ζM'' + ζM + ε * (1 / 2 * ζM ^ 2 + (qi + ℓ * δ') ^ 2 / hM) := by
      field_simp [hκ]
    have hR : κ ^ 2 * (1 / κ ^ 2 * R_M - 1 / κ * (qi' + ℓ * δ'')) =
        R_M - κ * (qi' + ℓ * δ'') := by field_simp [hκ]
    constructor
    · intro h4; have h4' := congr_arg (fun x => κ ^ 2 * x) h4; linear_combination h4' - hL + hR
    · intro h4; apply mul_left_cancel₀ (pow_ne_zero 2 hκ); linear_combination hL - hR + h4
  exact and_congr h1_iff (and_congr h2_iff (and_congr h3_iff h4_iff))

/-- Forward implication from the original ODEs (2.3)-(2.4) and trace ODEs (2.8) to the
matrix coupled ODE system (2.11) (Section 2.3). -/
theorem original_system_implies_coupling_ode
    {ℓ κ ε α α' β τSq δ qi δ' ζP ζM qi' δ'' ζP'' ζM'' F_ext R_P R_M : ℝ}
    (hκ : κ ≠ 0) :
    let hP := waterDepth ε ζP
    let hM := waterDepth ε ζM
    let GP := ε * (1 / 2) * ((-ℓ * δ' + qi) / hP) ^ 2 + κ ^ 2 * (1 / hP) * ζP''
    let GM := ε * (1 / 2) * ((ℓ * δ' + qi) / hM) ^ 2 + κ ^ 2 * (1 / hM) * ζM''
    (α * qi' + ε * α' * δ' * qi = -(1 / (2 * ℓ)) * jumpPair (ζP + GP) (ζM + GM) ∧
      τSq * δ'' + δ - ε * β * δ' ^ 2 - ε * (1 / 2) * α' * qi ^ 2 =
        avgPair (ζP + GP) (ζM + GM) + F_ext ∧
      ζP'' + (1 / κ ^ 2) * ζP + (ε / κ ^ 2) * ((1 / 2) * ζP ^ 2 + (qi - ℓ * δ') ^ 2 / hP) =
        (1 / κ ^ 2) * R_P + (1 / κ) * (qi' - ℓ * δ'') ∧
      ζM'' + (1 / κ ^ 2) * ζM + (ε / κ ^ 2) * ((1 / 2) * ζM ^ 2 + (qi + ℓ * δ') ^ 2 / hM) =
        (1 / κ ^ 2) * R_M - (1 / κ) * (qi' + ℓ * δ'')) →
    (couplingMatrix ℓ κ α τSq hP hM).mulVec ![qi', δ'', ζP'', ζM''] + linearVec ℓ δ ζP ζM =
      ε • quadVec ℓ α' β hP hM qi δ' ζP ζM + forcingVec F_ext R_P R_M :=
  (original_system_iff_coupling_ode hκ).mp

/-! ### 7-Dimensional Augmented Vector Field `G` and Source Terms `S_±` -/

/-- First four components `G_I = (G_1, G_2, G_3, G_4)^T` of the augmented 7-dimensional ODE
vector field (Appendix A.2, eq. `GencoupleODEapp3`). State vector convention:
`Θ = ![⟨q_i⟩, δ', ζ_+', ζ_-', δ, ζ_+, ζ_-]`. -/
def augmentedVectorFieldI (ℓ κ ε α α' β τSq : ℝ) (Θ : Fin 7 → ℝ) (R_P R_M F_ext : ℝ) :
    Fin 4 → ℝ :=
  let hP := waterDepth ε (Θ 5)
  let hM := waterDepth ε (Θ 6)
  (couplingMatrixTildeInv ℓ κ α τSq hP hM).mulVec
    (-linearVecTilde (Θ 4) (Θ 5) (Θ 6) +
      ε • quadVecTilde ℓ α' β hP hM (Θ 0) (Θ 1) (Θ 5) (Θ 6) +
      forcingVecTilde ℓ hP hM F_ext R_P R_M)

/-- Full 7-dimensional augmented ODE vector field `G` (eq. `ODEaugm`, Appendix A.2). -/
def augmentedVectorField (ℓ κ ε α α' β τSq : ℝ) (Θ : Fin 7 → ℝ) (R_P R_M F_ext : ℝ) :
    Fin 7 → ℝ :=
  let gI := augmentedVectorFieldI ℓ κ ε α α' β τSq Θ R_P R_M F_ext
  ![gI 0, gI 1, gI 2, gI 3, Θ 1, Θ 2, Θ 3]

/-- Right exterior momentum source term `S_+ = G_1 - ℓ G_2` (Section 2.4, eq. `defS`). -/
def sourceTermPlus (ℓ κ ε α α' β τSq : ℝ) (Θ : Fin 7 → ℝ) (R_P R_M F_ext : ℝ) : ℝ :=
  augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext 0 -
    ℓ * augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext 1

/-- Left exterior momentum source term `S_- = G_1 + ℓ G_2` (Section 2.4, eq. `defS`). -/
def sourceTermMinus (ℓ κ ε α α' β τSq : ℝ) (Θ : Fin 7 → ℝ) (R_P R_M F_ext : ℝ) : ℝ :=
  augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext 0 +
    ℓ * augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext 1

theorem augmentedVectorFieldI_def (ℓ κ ε α α' β τSq : ℝ) (Θ : Fin 7 → ℝ) (R_P R_M F_ext : ℝ) :
    augmentedVectorFieldI ℓ κ ε α α' β τSq Θ R_P R_M F_ext =
      let hP := waterDepth ε (Θ 5)
      let hM := waterDepth ε (Θ 6)
      (couplingMatrixTildeInv ℓ κ α τSq hP hM).mulVec
        (-linearVecTilde (Θ 4) (Θ 5) (Θ 6) +
          ε • quadVecTilde ℓ α' β hP hM (Θ 0) (Θ 1) (Θ 5) (Θ 6) +
          forcingVecTilde ℓ hP hM F_ext R_P R_M) := by rfl

theorem augmentedVectorField_def (ℓ κ ε α α' β τSq : ℝ) (Θ : Fin 7 → ℝ) (R_P R_M F_ext : ℝ) :
    augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext =
      let gI := augmentedVectorFieldI ℓ κ ε α α' β τSq Θ R_P R_M F_ext
      ![gI 0, gI 1, gI 2, gI 3, Θ 1, Θ 2, Θ 3] := by rfl

theorem sourceTermPlus_def (ℓ κ ε α α' β τSq : ℝ) (Θ : Fin 7 → ℝ) (R_P R_M F_ext : ℝ) :
    sourceTermPlus ℓ κ ε α α' β τSq Θ R_P R_M F_ext =
      augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext 0 -
        ℓ * augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext 1 := by rfl

theorem sourceTermMinus_def (ℓ κ ε α α' β τSq : ℝ) (Θ : Fin 7 → ℝ) (R_P R_M F_ext : ℝ) :
    sourceTermMinus ℓ κ ε α α' β τSq Θ R_P R_M F_ext =
      augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext 0 +
        ℓ * augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext 1 := by rfl

private theorem augmentedVectorField_mulVec
    {ℓ κ ε α α' β τSq R_P R_M F_ext : ℝ} {Θ Θ' : Fin 7 → ℝ}
    (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0)
    (hD : couplingDetD ℓ κ α τSq (waterDepth ε (Θ 5)) (waterDepth ε (Θ 6)) ≠ 0)
    (hG : Θ' = augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext) :
    let hP := waterDepth ε (Θ 5)
    let hM := waterDepth ε (Θ 6)
    (couplingMatrixTilde ℓ κ α τSq hP hM).mulVec ![Θ' 0, Θ' 1, Θ' 2, Θ' 3] =
      -linearVecTilde (Θ 4) (Θ 5) (Θ 6) +
        ε • quadVecTilde ℓ α' β hP hM (Θ 0) (Θ 1) (Θ 5) (Θ 6) +
        forcingVecTilde ℓ hP hM F_ext R_P R_M := by
  intro hP hM
  set rhs : Fin 4 → ℝ :=
    -linearVecTilde (Θ 4) (Θ 5) (Θ 6) +
      ε • quadVecTilde ℓ α' β hP hM (Θ 0) (Θ 1) (Θ 5) (Θ 6) +
      forcingVecTilde ℓ hP hM F_ext R_P R_M
  have hv : (![Θ' 0, Θ' 1, Θ' 2, Θ' 3] : Fin 4 → ℝ) =
      (couplingMatrixTildeInv ℓ κ α τSq hP hM).mulVec rhs := by
    ext i
    have hi := congr_fun hG ⟨i.1, by omega⟩
    rw [augmentedVectorField_def, augmentedVectorFieldI_def] at hi
    fin_cases i <;> simpa [rhs, hP, hM] using hi
  rw [hv, Matrix.mulVec_mulVec, couplingMatrixTilde_mul_inv hℓ hκ hD, Matrix.one_mulVec]

/-- Equivalence between the 7-dimensional augmented ODE `Θ' = G(...)` and the eliminated
block-triangular system (A.2). -/
theorem augmentedVectorField_iff_coupling_ode
    {ℓ κ ε α α' β τSq δ qi δ' ζP ζM ζP' ζM' qi' δ'' ζP'' ζM'' R_P R_M F_ext : ℝ}
    (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0)
    (hD : couplingDetD ℓ κ α τSq (waterDepth ε ζP) (waterDepth ε ζM) ≠ 0) :
    let hP := waterDepth ε ζP
    let hM := waterDepth ε ζM
    let Θ : Fin 7 → ℝ := ![qi, δ', ζP', ζM', δ, ζP, ζM]
    let Θ' : Fin 7 → ℝ := ![qi', δ'', ζP'', ζM'', δ', ζP', ζM']
    Θ' = augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext ↔
      (couplingMatrixTilde ℓ κ α τSq hP hM).mulVec ![qi', δ'', ζP'', ζM''] +
          linearVecTilde δ ζP ζM =
        ε • quadVecTilde ℓ α' β hP hM qi δ' ζP ζM + forcingVecTilde ℓ hP hM F_ext R_P R_M := by
  intro hP hM Θ Θ'
  set rhs : Fin 4 → ℝ :=
    -linearVecTilde δ ζP ζM + ε • quadVecTilde ℓ α' β hP hM qi δ' ζP ζM +
      forcingVecTilde ℓ hP hM F_ext R_P R_M
  constructor
  · intro hG
    have hmul : (couplingMatrixTilde ℓ κ α τSq hP hM).mulVec ![qi', δ'', ζP'', ζM''] = rhs := by
      have h0 := augmentedVectorField_mulVec hℓ hκ hD hG
      exact h0
    ext i
    have hi := congr_fun hmul i
    simp only [rhs, Pi.add_apply, Pi.neg_apply] at hi ⊢
    linarith
  · intro hode
    have hmul : (couplingMatrixTilde ℓ κ α τSq hP hM).mulVec ![qi', δ'', ζP'', ζM''] = rhs := by
      ext i
      have hi := congr_fun hode i
      simp only [rhs, Pi.add_apply, Pi.neg_apply] at hi ⊢
      linarith
    have hv : (![qi', δ'', ζP'', ζM''] : Fin 4 → ℝ) =
        (couplingMatrixTildeInv ℓ κ α τSq hP hM).mulVec rhs := by
      rw [← hmul, Matrix.mulVec_mulVec, couplingMatrixTildeInv_mul hℓ hκ hD, Matrix.one_mulVec]
    rw [augmentedVectorField_def]
    have hgI : augmentedVectorFieldI ℓ κ ε α α' β τSq Θ R_P R_M F_ext =
        (couplingMatrixTildeInv ℓ κ α τSq hP hM).mulVec rhs := by
      rw [augmentedVectorFieldI_def]; rfl
    rw [hgI]
    ext i
    fin_cases i
    · simpa [Θ'] using congr_fun hv 0
    · simpa [Θ'] using congr_fun hv 1
    · simpa [Θ'] using congr_fun hv 2
    · simpa [Θ'] using congr_fun hv 3
    · rfl
    · rfl
    · rfl

/-- Equivalence between the 7-dimensional augmented ODE `Θ' = G(...)` and the original
non-eliminated matrix coupled ODE system (2.11). -/
theorem augmentedVectorField_iff_original_coupling_ode
    {ℓ κ ε α α' β τSq δ qi δ' ζP ζM ζP' ζM' qi' δ'' ζP'' ζM'' R_P R_M F_ext : ℝ}
    (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0)
    (hhP : waterDepth ε ζP ≠ 0) (hhM : waterDepth ε ζM ≠ 0)
    (hD : couplingDetD ℓ κ α τSq (waterDepth ε ζP) (waterDepth ε ζM) ≠ 0) :
    let hP := waterDepth ε ζP
    let hM := waterDepth ε ζM
    let Θ : Fin 7 → ℝ := ![qi, δ', ζP', ζM', δ, ζP, ζM]
    let Θ' : Fin 7 → ℝ := ![qi', δ'', ζP'', ζM'', δ', ζP', ζM']
    Θ' = augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext ↔
      (couplingMatrix ℓ κ α τSq hP hM).mulVec ![qi', δ'', ζP'', ζM''] + linearVec ℓ δ ζP ζM =
        ε • quadVec ℓ α' β hP hM qi δ' ζP ζM + forcingVec F_ext R_P R_M := by
  intro hP hM Θ Θ'
  have hiff := augmentedVectorField_iff_coupling_ode (α' := α') (β := β) (δ := δ) (qi := qi)
    (δ' := δ') (ζP' := ζP') (ζM' := ζM') (qi' := qi') (δ'' := δ'') (ζP'' := ζP'') (ζM'' := ζM'')
    (R_P := R_P) (R_M := R_M) (F_ext := F_ext) hℓ hκ hD
  dsimp only at hiff
  rw [hiff]
  have hE_mat :
      (elimMatrix ℓ hP hM).mulVec
          ((couplingMatrix ℓ κ α τSq hP hM).mulVec ![qi', δ'', ζP'', ζM'']) =
        (couplingMatrixTilde ℓ κ α τSq hP hM).mulVec ![qi', δ'', ζP'', ζM''] := by
    rw [Matrix.mulVec_mulVec, elimMatrix_mul_couplingMatrix hℓ]
  have hE_rhs := elimMatrix_transforms_system (α' := α') (β := β) (δ := δ) (qi := qi)
    (δ' := δ') (F_ext := F_ext) (R_P := R_P) (R_M := R_M) hℓ hhP hhM
  dsimp only at hE_rhs
  constructor
  · intro htilde
    have hEq :
        (elimMatrix ℓ hP hM).mulVec
            ((couplingMatrix ℓ κ α τSq hP hM).mulVec ![qi', δ'', ζP'', ζM'']) =
          (elimMatrix ℓ hP hM).mulVec
            (-linearVec ℓ δ ζP ζM + ε • quadVec ℓ α' β hP hM qi δ' ζP ζM +
              forcingVec F_ext R_P R_M) := by
      rw [hE_mat, hE_rhs]
      ext i; have hi := congr_fun htilde i; simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
    have hcancel := congr_arg (elimMatrixInv ℓ hP hM).mulVec hEq
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, elimMatrixInv_mul,
      Matrix.one_mul, Matrix.one_mulVec] at hcancel
    ext i; have hi := congr_fun hcancel i; simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
  · intro horig
    have hEq :
        (couplingMatrix ℓ κ α τSq hP hM).mulVec ![qi', δ'', ζP'', ζM''] =
          -linearVec ℓ δ ζP ζM + ε • quadVec ℓ α' β hP hM qi δ' ζP ζM +
            forcingVec F_ext R_P R_M := by
      ext i; have hi := congr_fun horig i; simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
    have hmul := congr_arg (elimMatrix ℓ hP hM).mulVec hEq
    rw [hE_mat, hE_rhs] at hmul
    ext i; have hi := congr_fun hmul i; simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith

/-- Row 3 extraction from the augmented 7-dimensional ODE: if `Θ' = G(...)`, then `Θ' 2`
satisfies the exact right-contact trace ODE (2.8) of Proposition 2.1 with `f = Θ 0`,
`g = -ℓ Θ 1`, `f' = Θ' 0`, `g' = -ℓ Θ' 1`. -/
theorem augmentedVectorField_trace_row_plus
    {ℓ κ ε α α' β τSq R_P R_M F_ext : ℝ} {Θ Θ' : Fin 7 → ℝ}
    (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0)
    (hD : couplingDetD ℓ κ α τSq (waterDepth ε (Θ 5)) (waterDepth ε (Θ 6)) ≠ 0)
    (hG : Θ' = augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext) :
    Θ' 2 + (1 / κ ^ 2) * Θ 5 +
        (ε / κ ^ 2) * ((1 / 2) * Θ 5 ^ 2 + (Θ 0 - ℓ * Θ 1) ^ 2 / waterDepth ε (Θ 5)) =
      (1 / κ ^ 2) * R_P + (1 / κ) * (Θ' 0 - ℓ * Θ' 1) := by
  have hmul := augmentedVectorField_mulVec hℓ hκ hD hG
  dsimp only at hmul
  have hrow2 := congr_fun hmul 2
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, couplingMatrixTilde_def, linearVecTilde_def,
    quadVecTilde_def, forcingVecTilde_def] at hrow2
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue] at hrow2
  apply mul_left_cancel₀ (pow_ne_zero 2 hκ)
  have hL : κ ^ 2 * (Θ' 2 + 1 / κ ^ 2 * Θ 5 +
      ε / κ ^ 2 * (1 / 2 * Θ 5 ^ 2 + (Θ 0 - ℓ * Θ 1) ^ 2 / waterDepth ε (Θ 5))) =
      κ ^ 2 * Θ' 2 + Θ 5 + ε * (1 / 2 * Θ 5 ^ 2 + (Θ 0 - ℓ * Θ 1) ^ 2 / waterDepth ε (Θ 5)) := by
    field_simp [hκ]
  have hR : κ ^ 2 * (1 / κ ^ 2 * R_P + 1 / κ * (Θ' 0 - ℓ * Θ' 1)) =
      R_P + κ * (Θ' 0 - ℓ * Θ' 1) := by field_simp [hκ]
  linear_combination hL - hR + hrow2

/-- Row 4 extraction from the augmented 7-dimensional ODE: if `Θ' = G(...)`, then `Θ' 3`
satisfies the exact left-contact trace ODE (2.8) of Proposition 2.1 with `f = Θ 0`,
`g = -ℓ Θ 1`, `f' = Θ' 0`, `g' = -ℓ Θ' 1`. -/
theorem augmentedVectorField_trace_row_minus
    {ℓ κ ε α α' β τSq R_P R_M F_ext : ℝ} {Θ Θ' : Fin 7 → ℝ}
    (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0)
    (hD : couplingDetD ℓ κ α τSq (waterDepth ε (Θ 5)) (waterDepth ε (Θ 6)) ≠ 0)
    (hG : Θ' = augmentedVectorField ℓ κ ε α α' β τSq Θ R_P R_M F_ext) :
    Θ' 3 + (1 / κ ^ 2) * Θ 6 +
        (ε / κ ^ 2) * ((1 / 2) * Θ 6 ^ 2 + (Θ 0 + ℓ * Θ 1) ^ 2 / waterDepth ε (Θ 6)) =
      (1 / κ ^ 2) * R_M - (1 / κ) * (Θ' 0 + ℓ * Θ' 1) := by
  have hmul := augmentedVectorField_mulVec hℓ hκ hD hG
  dsimp only at hmul
  have hrow3 := congr_fun hmul 3
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, couplingMatrixTilde_def, linearVecTilde_def,
    quadVecTilde_def, forcingVecTilde_def] at hrow3
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue] at hrow3
  apply mul_left_cancel₀ (pow_ne_zero 2 hκ)
  have hL : κ ^ 2 * (Θ' 3 + 1 / κ ^ 2 * Θ 6 +
      ε / κ ^ 2 * (1 / 2 * Θ 6 ^ 2 + (Θ 0 + ℓ * Θ 1) ^ 2 / waterDepth ε (Θ 6))) =
      κ ^ 2 * Θ' 3 + Θ 6 + ε * (1 / 2 * Θ 6 ^ 2 + (Θ 0 + ℓ * Θ 1) ^ 2 / waterDepth ε (Θ 6)) := by
    field_simp [hκ]
  have hR : κ ^ 2 * (1 / κ ^ 2 * R_M - 1 / κ * (Θ' 0 + ℓ * Θ' 1)) =
      R_M - κ * (Θ' 0 + ℓ * Θ' 1) := by field_simp [hκ]
  linear_combination hL - hR + hrow3

/-! ### Fixed or Forced Object Case and Control Law (Appendix A.3) -/

/-- Block-triangular `3 × 3` matrix `M̃_forced` for a fixed or forced object
(Appendix A.3, eq. `defMtotapp2forced`). -/
def forcedMatrixTilde (ℓ κ α hP hM : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![α + κ / ℓ * avgPair (1 / hP) (1 / hM), 0, 0],
    ![-κ, κ ^ 2, 0],
    ![κ, 0, κ ^ 2]]

/-- Explicit inverse `M̃_forced⁻¹` (Appendix A.3). -/
def forcedMatrixTildeInv (ℓ κ α hP hM : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := α + κ / ℓ * avgPair (1 / hP) (1 / hM)
  ![![1 / a, 0, 0],
    ![(1 / κ) * (1 / a), 1 / κ ^ 2, 0],
    ![-(1 / κ) * (1 / a), 0, 1 / κ ^ 2]]

theorem forcedMatrixTilde_def (ℓ κ α hP hM : ℝ) :
    forcedMatrixTilde ℓ κ α hP hM =
      ![![α + κ / ℓ * avgPair (1 / hP) (1 / hM), 0, 0],
        ![-κ, κ ^ 2, 0], ![κ, 0, κ ^ 2]] := by rfl

theorem forcedMatrixTildeInv_def (ℓ κ α hP hM : ℝ) :
    forcedMatrixTildeInv ℓ κ α hP hM =
      let a := α + κ / ℓ * avgPair (1 / hP) (1 / hM)
      ![![1 / a, 0, 0], ![(1 / κ) * (1 / a), 1 / κ ^ 2, 0],
        ![-(1 / κ) * (1 / a), 0, 1 / κ ^ 2]] := by rfl

/-- Right-inverse verification `M̃_forced * M̃_forced⁻¹ = I`. -/
theorem forcedMatrixTilde_mul_inv {ℓ κ α hP hM : ℝ}
    (hκ : κ ≠ 0) (ha : α + κ / ℓ * avgPair (1 / hP) (1 / hM) ≠ 0) :
    forcedMatrixTilde ℓ κ α hP hM * forcedMatrixTildeInv ℓ κ α hP hM = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, forcedMatrixTilde_def, forcedMatrixTildeInv_def]
  set a := α + κ / ℓ * avgPair (1 / hP) (1 / hM)
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hκ, ha] <;> ring

/-- Left-inverse verification `M̃_forced⁻¹ * M̃_forced = I`. -/
theorem forcedMatrixTildeInv_mul {ℓ κ α hP hM : ℝ}
    (hκ : κ ≠ 0) (ha : α + κ / ℓ * avgPair (1 / hP) (1 / hM) ≠ 0) :
    forcedMatrixTildeInv ℓ κ α hP hM * forcedMatrixTilde ℓ κ α hP hM = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, forcedMatrixTilde_def, forcedMatrixTildeInv_def]
  set a := α + κ / ℓ * avgPair (1 / hP) (1 / hM)
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hκ, ha] <;> ring

/-- Right-hand side vector of the 3-dimensional forced system (A.6)
(eq. `GencoupleODEapp2forced`). -/
def forcedRhs (ℓ κ ε α' δ' δ'' qi ζP ζM R_P R_M : ℝ) : Fin 3 → ℝ :=
  let hP := waterDepth ε ζP
  let hM := waterDepth ε ζM
  let qT := quadVecTilde ℓ α' 0 hP hM qi δ' ζP ζM
  ![ε * qT 0 - jumpPair (R_P / hP) (R_M / hM) / (2 * ℓ) +
      (1 / 2) * κ * jumpPair (1 / hP) (1 / hM) * δ'',
    -ζP + ε * qT 2 + R_P - ℓ * κ * δ'',
    -ζM + ε * qT 3 + R_M - ℓ * κ * δ'']

/-- Reduced 5-dimensional augmented ODE vector field for a fixed or forced object
(Appendix A.3). State vector convention: `Θ = ![⟨q_i⟩, ζ_+', ζ_-', ζ_+, ζ_-]`. -/
def forcedVectorField (ℓ κ ε α α' δ' δ'' : ℝ) (Θ : Fin 5 → ℝ) (R_P R_M : ℝ) : Fin 5 → ℝ :=
  let hP := waterDepth ε (Θ 3)
  let hM := waterDepth ε (Θ 4)
  let gI := (forcedMatrixTildeInv ℓ κ α hP hM).mulVec
    (forcedRhs ℓ κ ε α' δ' δ'' (Θ 0) (Θ 3) (Θ 4) R_P R_M)
  ![gI 0, gI 1, gI 2, Θ 1, Θ 2]

/-- Exact external control force `F_ext` required to enforce a prescribed vertical motion
`δ_forced` (Appendix A.3, Remark `remcontrol`, with the corrected tilde quadratic terms
`Q̃_δ` and `Q̃_i`). -/
def forcedControlForce (ℓ κ ε α α' β τSq δ δ' δ'' qi ζP ζM R_P R_M : ℝ) : ℝ :=
  let hP := waterDepth ε ζP
  let hM := waterDepth ε ζM
  let a := α + κ / ℓ * avgPair (1 / hP) (1 / hM)
  let D := couplingDetD ℓ κ α τSq hP hM
  let qT := quadVecTilde ℓ α' β hP hM qi δ' ζP ζM
  δ - avgPair (R_P / hP) (R_M / hM) - ε * qT 1 - (1 / 4) * (D / a) * δ'' -
    (1 / 2) * (κ / a) * jumpPair (1 / hP) (1 / hM) *
      (ε * qT 0 - jumpPair (R_P / hP) (R_M / hM) / (2 * ℓ))

theorem forcedRhs_def (ℓ κ ε α' δ' δ'' qi ζP ζM R_P R_M : ℝ) :
    forcedRhs ℓ κ ε α' δ' δ'' qi ζP ζM R_P R_M =
      let hP := waterDepth ε ζP
      let hM := waterDepth ε ζM
      let qT := quadVecTilde ℓ α' 0 hP hM qi δ' ζP ζM
      ![ε * qT 0 - jumpPair (R_P / hP) (R_M / hM) / (2 * ℓ) +
          (1 / 2) * κ * jumpPair (1 / hP) (1 / hM) * δ'',
        -ζP + ε * qT 2 + R_P - ℓ * κ * δ'',
        -ζM + ε * qT 3 + R_M - ℓ * κ * δ''] := by rfl

theorem forcedVectorField_def (ℓ κ ε α α' δ' δ'' : ℝ) (Θ : Fin 5 → ℝ) (R_P R_M : ℝ) :
    forcedVectorField ℓ κ ε α α' δ' δ'' Θ R_P R_M =
      let hP := waterDepth ε (Θ 3)
      let hM := waterDepth ε (Θ 4)
      let gI := (forcedMatrixTildeInv ℓ κ α hP hM).mulVec
        (forcedRhs ℓ κ ε α' δ' δ'' (Θ 0) (Θ 3) (Θ 4) R_P R_M)
      ![gI 0, gI 1, gI 2, Θ 1, Θ 2] := by rfl

theorem forcedControlForce_def (ℓ κ ε α α' β τSq δ δ' δ'' qi ζP ζM R_P R_M : ℝ) :
    forcedControlForce ℓ κ ε α α' β τSq δ δ' δ'' qi ζP ζM R_P R_M =
      let hP := waterDepth ε ζP
      let hM := waterDepth ε ζM
      let a := α + κ / ℓ * avgPair (1 / hP) (1 / hM)
      let D := couplingDetD ℓ κ α τSq hP hM
      let qT := quadVecTilde ℓ α' β hP hM qi δ' ζP ζM
      δ - avgPair (R_P / hP) (R_M / hM) - ε * qT 1 - (1 / 4) * (D / a) * δ'' -
        (1 / 2) * (κ / a) * jumpPair (1 / hP) (1 / hM) *
          (ε * qT 0 - jumpPair (R_P / hP) (R_M / hM) / (2 * ℓ)) := by rfl

/-- Exact equivalence for the control problem (Appendix A.3, Remark `remcontrol`): the full
4-dimensional eliminated system (A.2) with prescribed `(δ, δ', δ'')` holds for
`(qi', δ'', ζP'', ζM'')` if and only if `(qi', ζP'', ζM'')` solves the 3-dimensional forced
system (A.6) and the external force `F_ext` equals `forcedControlForce`. -/
theorem forced_control_force_iff
    {ℓ κ ε α α' β τSq δ δ' δ'' qi ζP ζM qi' ζP'' ζM'' R_P R_M F_ext : ℝ}
    (ha : α + κ / ℓ * avgPair (1 / waterDepth ε ζP) (1 / waterDepth ε ζM) ≠ 0) :
    let hP := waterDepth ε ζP
    let hM := waterDepth ε ζM
    ((couplingMatrixTilde ℓ κ α τSq hP hM).mulVec ![qi', δ'', ζP'', ζM''] +
        linearVecTilde δ ζP ζM =
      ε • quadVecTilde ℓ α' β hP hM qi δ' ζP ζM + forcingVecTilde ℓ hP hM F_ext R_P R_M) ↔
    ((forcedMatrixTilde ℓ κ α hP hM).mulVec ![qi', ζP'', ζM''] =
        forcedRhs ℓ κ ε α' δ' δ'' qi ζP ζM R_P R_M ∧
      F_ext = forcedControlForce ℓ κ ε α α' β τSq δ δ' δ'' qi ζP ζM R_P R_M) := by
  intro hP hM
  set a := α + κ / ℓ * avgPair (1 / hP) (1 / hM)
  set j := jumpPair (1 / hP) (1 / hM)
  set d := τSq + κ * ℓ * avgPair (1 / hP) (1 / hM)
  set q0 := quadVecTilde ℓ α' β hP hM qi δ' ζP ζM 0
  set q1 := quadVecTilde ℓ α' β hP hM qi δ' ζP ζM 1
  set q2 := quadVecTilde ℓ α' β hP hM qi δ' ζP ζM 2
  set q3 := quadVecTilde ℓ α' β hP hM qi δ' ζP ζM 3
  have hq0 : quadVecTilde ℓ α' 0 hP hM qi δ' ζP ζM 0 = q0 := by simp [q0, quadVecTilde_def]
  have hq2 : quadVecTilde ℓ α' 0 hP hM qi δ' ζP ζM 2 = q2 := by simp [q2, quadVecTilde_def]
  have hq3 : quadVecTilde ℓ α' 0 hP hM qi δ' ζP ζM 3 = q3 := by simp [q3, quadVecTilde_def]
  have hD_eq : couplingDetD ℓ κ α τSq hP hM = -4 * a * d + κ ^ 2 * j ^ 2 := by
    rw [couplingDetD_def]
  have h4_row : ∀ (u v : Fin 4 → ℝ), u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 := by
    intro u v
    refine ⟨fun h => ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2, congr_fun h 3⟩, ?_⟩
    rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> assumption
  have h3_row : ∀ (u v : Fin 3 → ℝ), u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 := by
    intro u v
    refine ⟨fun h => ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2⟩, ?_⟩
    rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> assumption
  rw [h4_row, h3_row]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Fin.sum_univ_three, couplingMatrixTilde_def, linearVecTilde_def,
    forcingVecTilde_def, forcedMatrixTilde_def, forcedRhs_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue]
  rw [hq0, hq2, hq3, forcedControlForce_def]
  dsimp only
  rw [hD_eq]
  change (a * qi' + -(κ / 2) * j * δ'' + 0 * ζP'' + 0 * ζM'' + 0 =
        ε * q0 + -jumpPair (R_P / hP) (R_M / hM) / (2 * ℓ) ∧
      -(κ / 2) * j * qi' + d * δ'' + 0 * ζP'' + 0 * ζM'' + δ =
        ε * q1 + (avgPair (R_P / hP) (R_M / hM) + F_ext) ∧
      -κ * qi' + ℓ * κ * δ'' + κ ^ 2 * ζP'' + 0 * ζM'' + ζP = ε * q2 + R_P ∧
      κ * qi' + ℓ * κ * δ'' + 0 * ζP'' + κ ^ 2 * ζM'' + ζM = ε * q3 + R_M) ↔
    ((a * qi' + 0 * ζP'' + 0 * ζM'' =
        ε * q0 - jumpPair (R_P / hP) (R_M / hM) / (2 * ℓ) + 1 / 2 * κ * j * δ'' ∧
      -κ * qi' + κ ^ 2 * ζP'' + 0 * ζM'' = -ζP + ε * q2 + R_P - ℓ * κ * δ'' ∧
      κ * qi' + 0 * ζP'' + κ ^ 2 * ζM'' = -ζM + ε * q3 + R_M - ℓ * κ * δ'') ∧
      F_ext = δ - avgPair (R_P / hP) (R_M / hM) - ε * q1 -
        1 / 4 * ((-4 * a * d + κ ^ 2 * j ^ 2) / a) * δ'' -
        1 / 2 * (κ / a) * j * (ε * q0 - jumpPair (R_P / hP) (R_M / hM) / (2 * ℓ)))
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have hqi' : qi' = (ε * q0 - jumpPair (R_P / hP) (R_M / hM) / (2 * ℓ) +
        κ / 2 * j * δ'') / a := by
      rw [eq_div_iff ha]; linear_combination h0
    refine ⟨⟨by linear_combination h0, by linear_combination h2, by linear_combination h3⟩, ?_⟩
    have hF : F_ext = δ - avgPair (R_P / hP) (R_M / hM) - ε * q1 +
        (-(κ / 2) * j * qi' + d * δ'') := by linear_combination -h1
    rw [hF, hqi']; field_simp [ha]; ring
  · rintro ⟨⟨h0, h2, h3⟩, hF⟩
    have hqi' : qi' = (ε * q0 - jumpPair (R_P / hP) (R_M / hM) / (2 * ℓ) +
        κ / 2 * j * δ'') / a := by
      rw [eq_div_iff ha]; linear_combination h0
    refine ⟨by linear_combination h0, ?_, by linear_combination h2, by linear_combination h3⟩
    rw [hF, hqi']; field_simp [ha]; ring

/-! ### Symmetric Case Reduction (Appendix A.4) -/

/-- `2 × 2` lower-triangular coupling matrix `M_sym` for symmetric flows (Appendix A.4). -/
def symMatrix (ℓ κ τSq hP : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![τSq + κ * ℓ * (1 / hP), 0],
    ![ℓ * κ, κ ^ 2]]

/-- Explicit inverse `M_sym⁻¹` of the symmetric coupling matrix. -/
def symMatrixInv (ℓ κ τSq hP : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := τSq + κ * ℓ * (1 / hP)
  ![![1 / d, 0],
    ![-(ℓ / (κ * d)), 1 / κ ^ 2]]

theorem symMatrix_def (ℓ κ τSq hP : ℝ) :
    symMatrix ℓ κ τSq hP = ![![τSq + κ * ℓ * (1 / hP), 0], ![ℓ * κ, κ ^ 2]] := by rfl

theorem symMatrixInv_def (ℓ κ τSq hP : ℝ) :
    symMatrixInv ℓ κ τSq hP =
      let d := τSq + κ * ℓ * (1 / hP)
      ![![1 / d, 0], ![-(ℓ / (κ * d)), 1 / κ ^ 2]] := by rfl

/-- Right-inverse verification `M_sym * M_sym⁻¹ = I`. -/
theorem symMatrix_mul_inv {ℓ κ τSq hP : ℝ}
    (hκ : κ ≠ 0) (hd : τSq + κ * ℓ * (1 / hP) ≠ 0) :
    symMatrix ℓ κ τSq hP * symMatrixInv ℓ κ τSq hP = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, symMatrix_def, symMatrixInv_def]
  set d := τSq + κ * ℓ * (1 / hP)
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hκ, hd]; ring

/-- Left-inverse verification `M_sym⁻¹ * M_sym = I`. -/
theorem symMatrixInv_mul {ℓ κ τSq hP : ℝ}
    (hκ : κ ≠ 0) (hd : τSq + κ * ℓ * (1 / hP) ≠ 0) :
    symMatrixInv ℓ κ τSq hP * symMatrix ℓ κ τSq hP = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, symMatrix_def, symMatrixInv_def]
  set d := τSq + κ * ℓ * (1 / hP)
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hκ, hd]; ring

/-- Reduced 4-dimensional augmented ODE vector field for symmetric flows (Appendix A.4,
eq. `ODEaugmsym`). State vector convention: `Θ = ![δ', ζ_+', δ, ζ_+]`. -/
def symVectorField (ℓ κ ε β τSq : ℝ) (Θ : Fin 4 → ℝ) (R_P F_ext : ℝ) : Fin 4 → ℝ :=
  let hP := waterDepth ε (Θ 3)
  let qδSym := (1 / 2) * (Θ 3 ^ 2 / hP) + (β - (1 / 2) * ℓ ^ 2 * (1 / hP ^ 2)) * Θ 0 ^ 2
  let qPSym := -(1 / 2) * Θ 3 ^ 2 - ℓ ^ 2 * (1 / hP) * Θ 0 ^ 2
  let gI := (symMatrixInv ℓ κ τSq hP).mulVec
    ![-Θ 2 + ε * qδSym + (1 / hP) * R_P + F_ext,
      -Θ 3 + ε * qPSym + R_P]
  ![gI 0, gI 1, Θ 0, Θ 1]

theorem symVectorField_def (ℓ κ ε β τSq : ℝ) (Θ : Fin 4 → ℝ) (R_P F_ext : ℝ) :
    symVectorField ℓ κ ε β τSq Θ R_P F_ext =
      let hP := waterDepth ε (Θ 3)
      let qδSym := (1 / 2) * (Θ 3 ^ 2 / hP) + (β - (1 / 2) * ℓ ^ 2 * (1 / hP ^ 2)) * Θ 0 ^ 2
      let qPSym := -(1 / 2) * Θ 3 ^ 2 - ℓ ^ 2 * (1 / hP) * Θ 0 ^ 2
      let gI := (symMatrixInv ℓ κ τSq hP).mulVec
        ![-Θ 2 + ε * qδSym + (1 / hP) * R_P + F_ext,
          -Θ 3 + ε * qPSym + R_P]
      ![gI 0, gI 1, Θ 0, Θ 1] := by rfl

/-- Reduction of the 7-dimensional augmented vector field to the 4-dimensional symmetric vector
field when `⟨q_i⟩ = 0`, `ζ_- = ζ_+`, `ζ_-' = ζ_+'`, and `R_- = R_+` (Appendix A.4). -/
theorem augmented_reduces_to_symmetric
    {ℓ κ ε α α' β τSq δ δ' ζP ζP' R_P F_ext : ℝ}
    (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0)
    (ha : α + κ / ℓ * (1 / waterDepth ε ζP) ≠ 0)
    (hd : τSq + κ * ℓ * (1 / waterDepth ε ζP) ≠ 0) :
    let g := augmentedVectorField ℓ κ ε α α' β τSq ![0, δ', ζP', ζP', δ, ζP, ζP] R_P R_P F_ext
    let gs := symVectorField ℓ κ ε β τSq ![δ', ζP', δ, ζP] R_P F_ext
    g 0 = 0 ∧ g 2 = g 3 ∧ ![g 1, g 2, g 4, g 5] = gs := by
  intro g gs
  set hP := waterDepth ε ζP
  have hD_ne : couplingDetD ℓ κ α τSq hP hP ≠ 0 := by
    rw [couplingDetD_def, avgPair_apply, jumpPair_apply]
    have hD_eq : -4 * (α + κ / ℓ * ((1 / hP + 1 / hP) / 2)) *
        (τSq + κ * ℓ * ((1 / hP + 1 / hP) / 2)) + κ ^ 2 * (1 / hP - 1 / hP) ^ 2 =
        -4 * (α + κ / ℓ * (1 / hP)) * (τSq + κ * ℓ * (1 / hP)) := by ring
    rw [hD_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hd
  set rhsSym : Fin 2 → ℝ :=
    ![-δ + ε * ((1 / 2) * (ζP ^ 2 / hP) + (β - (1 / 2) * ℓ ^ 2 * (1 / hP ^ 2)) * δ' ^ 2) +
        (1 / hP) * R_P + F_ext,
      -ζP + ε * (-(1 / 2) * ζP ^ 2 - ℓ ^ 2 * (1 / hP) * δ' ^ 2) + R_P]
  set vSym : Fin 2 → ℝ := (symMatrixInv ℓ κ τSq hP).mulVec rhsSym
  have hvSym_mul : (symMatrix ℓ κ τSq hP).mulVec vSym = rhsSym := by
    rw [Matrix.mulVec_mulVec, symMatrix_mul_inv hκ hd, Matrix.one_mulVec]
  have hs0 := congr_fun hvSym_mul 0
  have hs1 := congr_fun hvSym_mul 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symMatrix_def, rhsSym,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hs0 hs1
  set rhs4 : Fin 4 → ℝ :=
    -linearVecTilde δ ζP ζP + ε • quadVecTilde ℓ α' β hP hP 0 δ' ζP ζP +
      forcingVecTilde ℓ hP hP F_ext R_P R_P
  have hM_eq : (couplingMatrixTilde ℓ κ α τSq hP hP).mulVec ![0, vSym 0, vSym 1, vSym 1] =
      rhs4 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, couplingMatrixTilde_def]
    dsimp only [rhs4]
    rw [linearVecTilde_def, quadVecTilde_def, forcingVecTilde_def]
    fin_cases i <;> simp [avgPair_apply, jumpPair_apply]
    · linear_combination hs0
    · linear_combination hs1
    · linear_combination hs1
  have hgI_eq : augmentedVectorFieldI ℓ κ ε α α' β τSq ![0, δ', ζP', ζP', δ, ζP, ζP] R_P R_P F_ext =
      ![0, vSym 0, vSym 1, vSym 1] := by
    rw [augmentedVectorFieldI_def]
    change (couplingMatrixTildeInv ℓ κ α τSq hP hP).mulVec rhs4 = ![0, vSym 0, vSym 1, vSym 1]
    rw [← hM_eq, Matrix.mulVec_mulVec, couplingMatrixTildeInv_mul hℓ hκ hD_ne, Matrix.one_mulVec]
  have hg_eq : g = ![0, vSym 0, vSym 1, vSym 1, δ', ζP', ζP'] := by
    dsimp only [g]; rw [augmentedVectorField_def, hgI_eq]; rfl
  have hgs_eq : gs = ![vSym 0, vSym 1, δ', ζP'] := by
    dsimp only [gs]; rw [symVectorField_def]; rfl
  rw [hg_eq, hgs_eq]
  refine ⟨rfl, rfl, ?_⟩
  ext i; fin_cases i <;> rfl

end Papers.arxiv_2307_01749
